<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([["object","load",1],["object","load",2],["object","error",3]]);

	const log = (label) => (e) => console.log(label, e.__id ?? 0);
	const handlers = {  };
	function act(node) {
		node.addEventListener('load', log('use-load'));
		node.addEventListener('error', log('use-error'));
	}
</script>

<div><object onload={log('onload')} onerror={log('onerror')} use:act></object></div>
