<script>
	import { emulate_browser } from './emulate.js';
	emulate_browser([['img', 'load']]);

	const props = { alt: '', onload: (e) => console.log('spread onload', e.type) };
</script>

<img {...props} />
