<script>
	import { render } from 'svelte/server';
	import App from './App.svelte';

	const { body } = render(App, { transformError: (error) => 'T ' + error.name });
</script>

{@html body}
