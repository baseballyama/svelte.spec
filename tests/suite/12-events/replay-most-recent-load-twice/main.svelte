<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([['img', 'load'], ['img', 'load']]);
</script>

<img alt="" onload={(e) => console.log('loaded', e.type)} />
