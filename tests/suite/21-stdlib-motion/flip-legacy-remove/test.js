import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.animate.flip.directive"],
	description: "Legacy mode: removing the last item of a keyed each block whose items use animate:flip (without an outro) removes it at once; the other items keep their rectangles, so they are not animated and get no transform (layout is stubbed: each label is 100 by 20 at top = 20 * index; ported from runtime-legacy/animation-flip-2)",
	html: '<button>Remove last</button><div class="list"><label>write some docs</label><label>start writing JSConf talk</label><label>buy some milk</label></div>',
	compileOptions: { runes: false },
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.HTMLElement.prototype;
		const saved = ['getBoundingClientRect', 'clientWidth', 'clientHeight'].map((k) => [k, Object.getOwnPropertyDescriptor(proto, k)]);
		Object.defineProperty(proto, 'getBoundingClientRect', {
			configurable: true,
			value() {
				if (this.tagName !== 'LABEL' || !this.parentNode) return { left: 0, top: 0, width: 0, height: 0, right: 0, bottom: 0, x: 0, y: 0 };
				const top = 20 * [...this.parentNode.children].indexOf(this);
				return { left: 0, top, width: 100, height: 20, right: 100, bottom: top + 20, x: 0, y: top };
			}
		});
		Object.defineProperty(proto, 'clientWidth', { configurable: true, get: () => 100 });
		Object.defineProperty(proto, 'clientHeight', { configurable: true, get: () => 20 });
		try {
			target.querySelector('button').click();
			flushSync();
			assert.htmlEqual(target.querySelector('.list').innerHTML, '<label>write some docs</label><label>start writing JSConf talk</label>');
			const labels = [...target.querySelectorAll('label')];
			for (const label of labels) assert.equal(label.style.transform, '', 'no transform on ' + label.textContent);
			raf.tick(raf.time + 100);
			for (const label of labels) assert.equal(label.style.transform, '', 'no transform on ' + label.textContent + ' after a frame');
			assert.htmlEqual(target.querySelector('.list').innerHTML, '<label>write some docs</label><label>start writing JSConf talk</label>');
		} finally {
			for (const [k, d] of saved) {
				if (d) Object.defineProperty(proto, k, d);
				else delete proto[k];
			}
		}
	},
});
