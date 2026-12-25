<script>
	import Value from './Value.svelte';
	import Has from './Has.svelte';
	let a = $state('value');
	let step = 0;
	const steps = [
		() => { a = undefined; },
		() => { a = null; },
		() => { a = 'again'; }
	];
</script><output><Value n="content" children={a}>content</Value><Value n="empty" children={a} /><Value n="element" children={a}><b>{a}</b>{#snippet row()}r{/snippet}</Value><Value n="text" children="t">content</Value><Has n="undefined" children={undefined}>content</Has><Has n="value" children={a}>content</Has></output><button onclick={() => steps[step++]()}>next</button>