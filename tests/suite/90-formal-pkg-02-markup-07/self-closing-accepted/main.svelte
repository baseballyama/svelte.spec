<script>
	import C from './C.svelte';
	export let s = 1;
</script>

<br /><input /><svg /><math><mi /></math><svg><rect /></svg>
<div>{s}</div><C /><svelte:element this={'p'} />
<slot />
