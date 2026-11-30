import { load_clauses } from '../../lib/chapter.js';

export async function load({ data, parent }) {
	const { toc } = await parent();
	const chapter = toc.find((c) => c.slug === data.chapter.slug);
	if (!chapter) return { ...data, components: [] };
	return { ...data, components: await load_clauses(chapter) };
}
