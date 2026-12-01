<script>
	import App from './App.svelte';
</script>

<button on:click={() => { new App({ target: document.body }); }}>x</button>
