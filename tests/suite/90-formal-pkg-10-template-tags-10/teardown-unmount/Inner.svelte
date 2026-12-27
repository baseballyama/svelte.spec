<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let on = $state(false);
	let xs = $state(['a', 'b']);
	const plain = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<i>' + p() + '</i>';
			},
			setup: (el) => {
				inserted(el, p());
				const end = 'of ' + p();
				return () => console.log('stop ' + end);
			}
		};
	});
	const live = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<b>' + p() + '</b>';
			},
			setup: (el) => {
				inserted(el, p());
				$effect(() => {
					console.log('run ' + (p()));
					const end = p();
					return () => console.log('halt ' + end);
				});
				const end = 'of ' + p();
				return () => console.log('stop ' + end);
			}
		};
	});
</script>

{@render plain('top')}{#if on}<div>{@render live(xs[0])}</div>{@render live('two')}{/if}{#each xs as x}<p>{@render plain(x)}</p>{/each}<button onclick={() => { on = !on }}>x</button><button onclick={() => { xs = ['z'] }}>x</button>
