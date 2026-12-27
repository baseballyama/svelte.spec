<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
	let v = $state('parent');
</script>

<Child>{v}<p slot="x" let:v title={v}>{v}</p><svelte:fragment slot="y" let:v let:o={{ a: [b] }}>{v}{b}</svelte:fragment><Leaf slot="z" let:v={w} label={w}>{w}{v}</Leaf></Child><button onclick={() => { v = 'changed' }}>x</button>
