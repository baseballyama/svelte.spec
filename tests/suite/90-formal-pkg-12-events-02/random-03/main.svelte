<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		a: {  },
		c: { ontouchstartcapture: fn('c-capture', 'prevent') },
		d: { ontouchstart: fn('d') },
		e: { ontouchstart: fn('e') },
		f: { ontouchstart: fn('f') }
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" ontouchstart={function (...args) { called('b', this, args, 'imm'); }}>
		<div data-n="c" {...objects.c}>
			<div data-n="d" {...objects.d}>
				<div data-n="e" {...objects.e}>
					<div data-n="f" {...objects.f}>f</div>
				</div>
			</div>
		</div>
	</div>
</div>
