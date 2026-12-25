<script>
	import { script } from './run.js';
	const uid = $props.id();
	script('server', uid);
</script>

<i id={uid}>{uid}</i>
