<script>
	import { setContext, hasContext } from 'svelte';
	import { first, second } from './context.js';
	const [getFirst, setFirst, hasFirst] = first;
	const [getSecond, setSecond, hasSecond] = second;
	setFirst('one');
	setContext('one', 'string key');
	setFirst(undefined);
</script>

<p>{hasFirst()} {String(getFirst())} {hasSecond()} {hasContext('one')}</p>
