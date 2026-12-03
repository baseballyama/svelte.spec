<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([["img","load",1]]);

	const log = (label) => (e) => console.log(label, e.__id ?? 0);
	const handlers = { onerror: log('spread-error') };
	function act(node) {
		node.addEventListener('load', log('use-load'));
		node.addEventListener('error', log('use-error'));
	}
</script>

<div><img alt="" onload={log('onload')} {...handlers} /></div>
