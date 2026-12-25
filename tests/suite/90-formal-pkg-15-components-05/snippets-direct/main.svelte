<script>
	import Slots from './Slots.svelte';
	let a = $state(1);
	let step = 0;
	const steps = [
		() => { a = 2; }
	];
</script><output><Slots>one{#snippet row(i, s)}<b>{i}{s}{a}</b>{/snippet} two {a}{#snippet head()}h{a}{/snippet}</Slots><Slots>{#snippet children()}block {a}{/snippet}{#snippet row(i)}({i}){/snippet}</Slots><Slots>{#snippet head()}{@render row(0, 'h')}{/snippet}{#snippet row(i, s)}[{i}{s}]{/snippet}{@render row(9, 'c')}</Slots></output><button onclick={() => steps[step++]()}>next</button>