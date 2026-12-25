<script>
	import { script } from './run.js';
	const uid = $props.id();
	script('then1', uid);
</script>

<i id={uid}>{uid}</i>
