<script>
	let xs = $state.raw([]);
	let k = $state.raw(0);
	const steps = [
		() => {  },
		() => { xs = [1, 2]; },
		() => { k = 1; },
		() => { xs = [2]; },
		() => { xs = []; },
		() => { k = 0; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

{#each xs as x (x)}<p>{x}</p><style>p { color: rgb(1, 1, 1); }</style>{:else}<style>b { color: rgb(2, 2, 2); }</style>{/each}
{#key k}<b>{k}</b>{#if k}<style>b { color: rgb(3, 3, 3); }</style>{/if}{/key}
{#await k then v}{#if v}<div><style>i { color: rgb(4, 4, 4); }</style></div>{/if}{/await}
