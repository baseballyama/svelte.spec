<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([["embed","error",1]]);

	const log = (label) => (e) => console.log(label, e.__id ?? 0);
	const handlers = {  };
	function act(node) {
		node.addEventListener('load', log('use-load'));
		node.addEventListener('error', log('use-error'));
	}
</script>

<div><embed onerror={log('onerror')} use:act /></div>
