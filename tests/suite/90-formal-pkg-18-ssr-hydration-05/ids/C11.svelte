<script>
	import { script } from './run.js';
	const uid = $props.id();
	script('client', uid);
</script>

<i id={uid}>{uid}</i>
