import { get_spec_index } from '../../lib/spec-index.js';
import { read_coverage } from '../../lib/server/site.js';

export function load() {
	const index = get_spec_index();
	/** @type {Record<string, string>} requirement id -> chapter slug */
	const req_chapters = {};
	for (const [id, entry] of Object.entries(index.ids)) {
		if (entry.kind === 'req') req_chapters[id] = entry.chapter;
	}
	return { coverage: read_coverage(), req_chapters };
}
