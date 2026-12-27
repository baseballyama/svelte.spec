<script>
	import { createRawSnippet } from 'svelte';
	const text = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return ' only text ';
			}
		};
	});
	const lead = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return 'lead <b>1</b>';
			}
		};
	});
	const comment = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return '<!-- c --><b>1</b>';
			}
		};
	});
</script>

<p>[{@render text()}]</p><p>[{@render lead()}]</p><p>[{@render comment()}]</p>
