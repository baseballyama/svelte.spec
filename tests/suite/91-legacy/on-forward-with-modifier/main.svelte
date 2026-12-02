<script>
	import Button from './Button.svelte';
</script>

<Button on:click={(e) => console.log('prevented', e.defaultPrevented)} />
