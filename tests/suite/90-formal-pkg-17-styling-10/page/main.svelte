<script>
	import { mount, unmount } from 'svelte';
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import E from './E.svelte';
	import F from './F.svelte';
	import N from './N.svelte';
	import G from './G.svelte';
	import H from './H.svelte';

	export const api = { mount, unmount, B, C };
</script>

<main><A><B /></A><B><A /></B><A><A /></A><E><F /></E><F><E /></F><E><E /></E><A><E /></A><E><A /></E><N /><H /><G /></main>
