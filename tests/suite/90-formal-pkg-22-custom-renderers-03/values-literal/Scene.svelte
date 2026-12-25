<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let t = $derived(state.t);
</script>
<box a={42} b="{false}" c={true} d={null} e={undefined} f={[1, 'a']} g={{ k: 1 }} h={'s'} i="{''}" j={0}></box><svelte:element this={t} a={42} b={false} c={null} d="{'s'}"></svelte:element>
