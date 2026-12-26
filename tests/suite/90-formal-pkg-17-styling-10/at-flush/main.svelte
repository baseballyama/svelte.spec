<script>
	import { mount, unmount } from 'svelte';
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import E from './E.svelte';
	import F from './F.svelte';
	import N from './N.svelte';
	import T from './T.svelte';
	import G from './G.svelte';
	import H from './H.svelte';

	export const api = { mount, unmount, components: [A, B, C, E, F, N, T, G, H] };
</script>
