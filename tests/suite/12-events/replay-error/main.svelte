<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([['img', 'error']]);
</script>

<img alt="" onerror={(e) => console.log('onerror', e.type)} />
