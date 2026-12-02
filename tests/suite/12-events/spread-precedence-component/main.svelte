<script>
	import Button from './Button.svelte';
	const spread = { onclick: () => console.log('spread') };
</script>

<Button onclick={() => console.log('attribute')} {...spread}>a</Button>
<Button {...spread} onclick={() => console.log('attribute')}>b</Button>
