<script>
	import { script } from './run.js';
	const uid = $props.id();
	script('last', uid);
</script>

<i id={uid}>{uid}</i>
