import { defineTest } from '#harness';

/** Creates an element in the document with the given inline style. */
function el(style = '', tag = 'div') {
	const node = document.createElement(tag);
	node.style.cssText = style;
	document.body.append(node);
	return node;
}
function path(style = 'stroke-linecap: butt', length = 100) {
	const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
	const node = document.createElementNS('http://www.w3.org/2000/svg', 'path');
	node.setAttribute('style', style);
	// jsdom has no SVG geometry: stub getTotalLength
	node.getTotalLength = () => length;
	svg.append(node);
	document.body.append(svg);
	return node;
}
export default defineTest({
	spec: ["lib.transition.params-default"],
	description: "The defaults apply to undefined only: delay, duration and easing given as null are used as given, blur amount null gives blur(0px), slide axis null is the horizontal axis, draw speed null gives an Infinity duration (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		for (const name of ['fade', 'blur', 'fly', 'slide', 'scale']) {
			const config = module[name](el('height: 10px'), { delay: null, duration: null });
			assert.equal(config.delay, null, name + ' delay');
			assert.equal(config.duration, null, name + ' duration');
		}
		assert.equal(module.draw(path(), { delay: null }).delay, null, 'draw delay');
		// easing: null is returned as the easing of the configuration
		for (const name of ['fade', 'blur', 'fly', 'slide', 'scale']) {
			assert.equal(module[name](el('height: 10px'), { easing: null }).easing, null, name + ' easing');
		}
		assert.equal(module.draw(path(), { easing: null }).easing, null, 'draw easing');
		// blur amount: SplitCssUnit(null) is « null, "px" », and u * null is 0, so there is no blur (not the default 5px)
		const blur = module.blur(el(), { amount: null }).css(0.5, 0.5);
		assert.match(blur, /filter:\s*blur\(\s*0px\s*\)/, 'blur amount null: ' + blur);
		// slide axis: null is not "y", so the horizontal properties are used
		const slide = module.slide(el('width: 10px; height: 20px'), { axis: null }).css(0.5, 0.5);
		const props = slide.split(';').map((d) => d.split(':')[0].trim()).filter(Boolean);
		assert.ok(props.includes('width') && props.includes('padding-left') && props.includes('padding-right') && props.includes('min-width'), 'slide axis null: ' + slide);
		assert.ok(!props.includes('height') && !props.includes('min-height'), 'slide axis null: ' + slide);
		// draw duration: null is used as given (not 800, and not len / speed)
		assert.equal(module.draw(path(), { duration: null }).duration, null, 'draw duration null');
		assert.equal(module.draw(path(), { duration: null, speed: 2 }).duration, null, 'draw duration null with speed');
		// draw speed: null with duration undefined gives len / null, that is Infinity (not the default 800)
		assert.equal(module.draw(path(), { speed: null }).duration, Infinity, 'draw speed null');
	},
});
