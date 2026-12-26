<script>
	import { say, stores } from './data.js';
	const [a] = stores;
</script>

{say(() => $a)}{say(() => $a)}
