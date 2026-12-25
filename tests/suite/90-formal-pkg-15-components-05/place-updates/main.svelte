<script>
	import List from './List.svelte';
	let xs = $state([1, 2]);
	let on = $state(true);
	let kids = $state([]);
	let step = 0;
	const steps = [
		() => { kids = ['k']; },
		() => { xs = []; },
		() => { kids = ['l', 'm']; xs = [3]; },
		() => { on = false; },
		() => { kids = ['n']; },
		() => { on = true; }
	];
</script><output><div>{#each xs as x}<i>{x}</i>{/each}<List {kids} />{#if on}<b>on</b><List {kids}>!</List>{:else}<List kids={['else']} />{/if}<List {kids} />end</div></output><button onclick={() => steps[step++]()}>next</button>