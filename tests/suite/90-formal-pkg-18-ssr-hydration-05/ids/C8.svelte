<script>
	import { script } from './run.js';
	import C9 from './C9.svelte';
	const uid = $props.id();
	script('then', uid);
</script>

<i id={uid}>{uid}</i><C9 />
