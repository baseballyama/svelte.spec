<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		b: { onclick: fn('b') },
		f: { onclick: fn('f') }
	});
</script>

<div data-n="a" onclick={function (...args) { called('a', this, args, 'stop'); }}>
	<div data-n="b" {...objects.b}>
		<div data-n="c" onclick={function (...args) { called('c', this, args); }}>
			<div data-n="d" onclick={function (...args) { called('d', this, args); }}>
				<div data-n="e" onclick={function (...args) { called('e', this, args, 'prevent'); }}>
					<div data-n="f" {...objects.f}>f</div>
				</div>
			</div>
		</div>
	</div>
</div>
