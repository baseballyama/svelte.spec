<script>
	import Wrapper from './Wrapper.svelte';
	let k = $state(0);
</script>

<Wrapper>
	<button class="snippet" onclick={() => console.log('snippet click')} onping={() => console.log('snippet ping')}>a</button>
</Wrapper>
<svelte:boundary>
	<button class="boundary" onclick={() => console.log('boundary click')} onping={() => console.log('boundary ping')}>b</button>
</svelte:boundary>
{#key k}
	<button class="key" onclick={() => console.log('key click', k)} onping={() => console.log('key ping', k)}>c</button>
{/key}
<button class="rekey" onclick={() => k++}>rekey</button>
