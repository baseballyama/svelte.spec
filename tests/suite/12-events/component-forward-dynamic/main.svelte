<script>
	import Button from './Button.svelte';
	let handler = $state(() => console.log('first'));
	let ping = $state(() => console.log('ping first'));
</script>

<Button onclick={handler} onping={ping}>x</Button>
<button class="change" onclick={() => { handler = () => console.log('second'); ping = undefined; }}>change</button>
