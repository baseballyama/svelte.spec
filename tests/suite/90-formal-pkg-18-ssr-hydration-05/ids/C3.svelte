<script>
	import { script } from './run.js';
	const uid = $props.id();
	script('a11', uid);
</script>

<i id={uid}>{uid}</i>
