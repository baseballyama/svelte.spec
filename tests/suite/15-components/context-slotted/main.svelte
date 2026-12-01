<script>
	import { setContext } from 'svelte';
	import Provider from './Provider.svelte';
	import Consumer from './Consumer.svelte';
	setContext('who', 'app');
</script>

<Provider><Consumer /></Provider>
<Consumer />
