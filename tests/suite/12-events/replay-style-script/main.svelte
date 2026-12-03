<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([
		['style', 'load'],
		['script', 'load']
	]);
</script>

<div>
	<style onload={(e) => console.log('style', e.type)}></style>
	<script type="text/x-none" onload={(e) => console.log('script', e.type)}></script>
</div>
