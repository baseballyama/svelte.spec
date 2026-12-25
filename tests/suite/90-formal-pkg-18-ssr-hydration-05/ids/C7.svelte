<script>
	import { script } from './run.js';
	const uid = $props.id();
	script('c', uid);
</script>

<i id={uid}>{uid}</i>
