<script>
	import Value from './Value.svelte';
	let a = $state('value');
	let children = $state('short');
	let step = 0;
	const steps = [
		() => { children = 'other'; },
		() => { a = 'again'; }
	];
</script><output><Value n="shorthand" {children}>content</Value><Value n="quoted" children="{a}">content</Value><Value n="chunks" children="x{a}y">content</Value><Value n="no value" children>content</Value></output><button onclick={() => steps[step++]()}>next</button>