<script>
	import './match-media.js';
	import { prefersReducedMotion } from 'svelte/motion';

	// The host stub reports that the media query matches while the component is rendered; it is
	// restored by the template below, after the value has been read.
	const query = '(prefers-reduced-motion: reduce)';
	const previous = window.__specMedia.matches[query];
	window.__specMedia.matches[query] = true;
	const restore = () => {
		window.__specMedia.matches[query] = previous;
		return '';
	};
</script>

<p>{prefersReducedMotion.current}</p>{restore()}
