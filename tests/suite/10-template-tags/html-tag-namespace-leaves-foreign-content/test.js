import { defineTest } from '#harness';

const HTML = 'http://www.w3.org/1999/xhtml';
const SVG = 'http://www.w3.org/2000/svg';
const MATHML = 'http://www.w3.org/1998/Math/MathML';

export default defineTest({
	spec: ['html-tag.namespace'],
	description:
		'In an SVG or MathML fragment, a tag of the markup of an HTML tag that leaves foreign content (div) creates an HTML element next to the outermost SVG elements of the markup, and the markup after it is in the SVG (MathML) namespace again (client only: what the HTML parser makes of such markup in the server output is implementation-defined)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync }) {
		const children = (el) => [...el.children].map((e) => [e.localName, e.namespaceURI]);
		const [sole, siblings] = target.querySelectorAll('svg');
		const first = [['g', SVG], ['div', HTML], ['circle', SVG]];
		assert.deepEqual(children(sole), first);
		assert.deepEqual(children(siblings), [['path', SVG], ...first]);
		assert.deepEqual(children(sole.querySelector('div')), [['rect', HTML]]);
		assert.deepEqual(children(target.querySelector('mrow')), [['mi', MATHML], ['div', HTML], ['mo', MATHML]]);

		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(children(sole), first);
		assert.deepEqual(children(siblings), [['path', SVG], ...first]);
		assert.equal(sole.querySelector('g').childNodes.length, 0);
	}
});
