<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([['img', 'load'], ['img', 'error']]);

	function act(node) {
		node.addEventListener('load', () => console.log('action load'));
		node.addEventListener('error', () => console.log('action error'));
	}
</script>

<img alt="" use:act />
