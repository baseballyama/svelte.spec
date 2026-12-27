<script>
	import { onDestroy } from 'svelte';
	import { log, boom } from './helpers.js';
	import Child from './Child.svelte';
	import Shape from './Shape.svelte';
	import Formula from './Formula.svelte';

	let o = $state({ a: 'spread', b: log('o', 2) });
	let Any = $state(Child);
	let Null = $state(null);
	onDestroy(() => log('app gone'));
	log('app');
</script>

<Child a={log('a', 1)} {...o} c="x{3}">content {o.b}</Child><Child {...o} a>{#snippet row(x)}<td>{x}{o.a}</td>{/snippet}</Child><Child></Child><Any a={'dynamic'}></Any><Null a={boom('no')}>never</Null><Child --x={'1px'} --y={null} --z="a{2}"></Child><div><svg><Shape --x="red"></Shape></svg></div><math><Formula --x="red"></Formula></math>
