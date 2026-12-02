<script>
	import { setContext } from 'svelte';
	import B from './B.svelte';

	setContext('greeting', 'hello');
	await Promise.resolve();
	let recipient = 'world';
</script>

<B {recipient} />
