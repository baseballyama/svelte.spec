<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([['img', 'load']]);
</script>

<div><img alt="" onload={() => console.log('loaded')} /></div>
