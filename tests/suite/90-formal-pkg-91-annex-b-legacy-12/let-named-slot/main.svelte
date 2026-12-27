<svelte:options runes={false} />

<script>
	import Mid from './Mid.svelte';
	let v = 'parent';
</script>

<Mid>{v}<p slot="x" let:v title={v}>{v}</p><svelte:fragment slot="y" let:v let:o={{ a: [b] }}>{v}{b}</svelte:fragment></Mid><button onclick={() => { v = 'changed' }}>x</button>
