import { find_chapter } from '../../lib/server/site.js';

export function load() {
	// Annex A (folder 90-*) holds the collected grammar
	return { chapter: find_chapter((c) => c.dir.startsWith('90-')) };
}
