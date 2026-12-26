<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	let xs = $state.raw(build([1, 2, 3, 4]));
	const tag = build('p');
	const fns = build({a1: {fn: 'a1'}, b2: {fn: 'b2'}, a3: {fn: 'a3'}, a4: {fn: 'a4'}, a5: {fn: 'a5'}, a6: {fn: 'a6'}, b6: {fn: 'b6'}});
	const ops = [
		() => { xs = build([4, 2, 1, 3]); },
		() => { xs = build([1]); },
		() => { xs = build([3, 1, 2]); },
		() => { xs = build([2, 1, 3, 4]); },
		() => { xs = build([5]); },
		() => { xs = build([6, 5]); },
		() => { xs = build([]); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<ul>{#each xs as x (x)}<li use:fns.a1 {@attach fns.b2}><div use:fns.a3>{x}</div></li>{x}{:else}<div use:fns.a4></div>{/each}</ul>{#each xs as x (x)}<div use:fns.a5>{x}</div><svelte:element this={tag} use:fns.a6 {@attach fns.b6}>{x}</svelte:element>{/each}
