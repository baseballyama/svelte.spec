<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([['img', 'load'], ['#d', 'load']]);

	/** @param {string} id @param {Event} e */
	function record(id, e) {
		const fired = globalThis.__event_test_fired ?? [];
		const index = fired.findIndex(([el, event]) => el === id && event === e);
		console.log(id, e.type, index);
	}

	const props = { alt: '', id: 'b', onload: (e) => record('b', e) };

	function act(node) {
		node.addEventListener('load', (e) => record('c', e));
	}
</script>

<img alt="" id="a" onload={(e) => record('a', e)} />
<img {...props} />
<img alt="" id="c" use:act />
<img alt="" id="d" onload={(e) => record('d', e)} />
