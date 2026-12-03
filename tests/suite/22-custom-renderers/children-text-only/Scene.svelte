<svelte:options customRenderer="./renderer.js" />
<script>
	import Wrapper from './Wrapper.svelte';
	let n = $state(1);
	export function inc() { n += 1; }
</script>
<Wrapper>test</Wrapper><Wrapper>n = {n}</Wrapper><Wrapper />
