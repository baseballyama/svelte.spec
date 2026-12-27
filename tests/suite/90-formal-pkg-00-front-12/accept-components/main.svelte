<script>
	import A from './A.svelte';
	import * as ns from './ns.js';
	let v = $state(0);
</script>

<A a="1" {v} bind:value={v} --color="red" onclick={() => {}}>{#snippet head(x)}{x}{/snippet}<p>a</p></A>
<ns.B {...{ a: 1 }} />
