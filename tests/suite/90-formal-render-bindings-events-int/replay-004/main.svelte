<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([["embed","error",1],["embed","error",2],["embed","load",3]]);

	const log = (label) => (e) => console.log(label, e.__id ?? 0);
	const handlers = {  };
	function act(node) {
		node.addEventListener('load', log('use-load'));
		node.addEventListener('error', log('use-error'));
	}
</script>

<div><embed onload={log('onload')} use:act /></div>
