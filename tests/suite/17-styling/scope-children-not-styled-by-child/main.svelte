<script>
	import Wrapper from './Wrapper.svelte';
	import Slotted from './Slotted.svelte';
</script>

<Wrapper>
	<p class="passed">x</p>
	{#snippet extra()}<p class="snippet">y</p>{/snippet}
</Wrapper>
<Slotted><p class="slot">z</p></Slotted>
