<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([
		['link', 'load'],
		['embed', 'load'],
		['object', 'load'],
		['track', 'load']
	]);
</script>

<link rel="x" onload={(e) => console.log('link', e.type)} />
<embed onload={(e) => console.log('embed', e.type)} />
<object title="" onload={(e) => console.log('object', e.type)}></object>
<video><track onload={(e) => console.log('track', e.type)} /></video>
