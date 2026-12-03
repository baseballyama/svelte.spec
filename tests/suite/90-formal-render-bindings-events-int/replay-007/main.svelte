<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([["object","error",1]]);

	const log = (label) => (e) => console.log(label, e.__id ?? 0);
	const handlers = {  };
	function act(node) {
		node.addEventListener('load', log('use-load'));
		node.addEventListener('error', log('use-error'));
	}
</script>

<div><object onerror={log('onerror')}></object></div>
