<script>
	import { script } from './run.js';
	const uid = $props.id();
	script('b', uid);
</script>

<i id={uid}>{uid}</i>
