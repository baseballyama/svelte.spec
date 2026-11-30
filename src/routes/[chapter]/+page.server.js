import { error } from '@sveltejs/kit';
import { chapter_slugs, find_chapter } from '../../lib/server/site.js';

export function entries() {
	return chapter_slugs().map((chapter) => ({ chapter }));
}

export function load({ params }) {
	const chapter = find_chapter((c) => c.slug === params.chapter);
	if (!chapter) error(404, `No chapter named ${params.chapter}`);
	return { chapter };
}
