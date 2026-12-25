<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		d: { onclick: fn('d') }
	});
</script>

<div data-n="a" onclick={function (...args) { called('a', this, args, 'imm'); }} onclickcapture={function (...args) { called('a-capture', this, args); }}>
	<div data-n="b" onclick={function (...args) { called('b', this, args); }}>
		<div data-n="c" onclick={function (...args) { called('c', this, args, 'imm'); }}>
			<div data-n="d" {...objects.d}>
				<div data-n="e" onclick={function (...args) { called('e', this, args); }}>
					<div data-n="f" onclick={function (...args) { called('f', this, args, 'imm'); }}>f</div>
				</div>
			</div>
		</div>
	</div>
</div>
