import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import C2 from './C2.svelte';
import C3 from './C3.svelte';
import C4 from './C4.svelte';
import C5 from './C5.svelte';
import C6 from './C6.svelte';
import C7 from './C7.svelte';
import C8 from './C8.svelte';
import C9 from './C9.svelte';
import C10 from './C10.svelte';
import C11 from './C11.svelte';
import C12 from './C12.svelte';

/** The error or the content of each component. */
export const run = () =>
	[C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12].map((C) => {
		try {
			return render(C).body.replace(/<!--.*?-->/g, '').trim();
		} catch (e) {
			return e.name;
		}
	});
