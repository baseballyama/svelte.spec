<script>
	import { render } from 'svelte/server';
	import App from './App.svelte';

	const { body } = render(App);
</script>

{@html body}
