<script>
	import { fromAction } from 'svelte/attachments';
	function make(name) {
		return function action(node) {
			const result = {
				update() {},
				destroy(...args) {
					console.log(['destroy ' + name, args.length, this === result]);
				}
			};
			return result;
		};
	}
	const a = fromAction(make('a'), () => 0);
	const b = fromAction(make('b'), () => 0);
	let which = $state('a');
	let show = $state(true);
</script>

<button onclick={() => (which = 'b')}>swap</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {@attach which === 'a' ? a : b}></div>
{/if}
